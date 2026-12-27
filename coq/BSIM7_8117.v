(* BSIM7_8117.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8117) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=160837418258395 ops=35888781 p=12 *)
Lemma bsim_8117_00 : halts (TM_from_str "1RB0LD_1RC1LF_1LD0RA_1LG1LE_0LF0RB_0LA0LE_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35888797). vm_cast_no_check (eq_refl (Some true)). Qed.
