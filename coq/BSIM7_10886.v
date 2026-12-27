(* BSIM7_10886.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10886) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=210310764900088 ops=45885275 p=10 *)
Lemma bsim_10886_00 : halts (TM_from_str "1RB0RA_1LC1RA_1LA1LD_0LE0LG_1LC1LF_---0LE_0RC0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 45885291). vm_cast_no_check (eq_refl (Some true)). Qed.
