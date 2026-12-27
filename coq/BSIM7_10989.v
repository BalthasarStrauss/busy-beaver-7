(* BSIM7_10989.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10989) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=219902430415301 ops=46486256 p=12 *)
Lemma bsim_10989_00 : halts (TM_from_str "1RB0LG_1RC1RB_1LD0RA_0LF1LE_---1LF_0LA0LD_1LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46486272). vm_cast_no_check (eq_refl (Some true)). Qed.
