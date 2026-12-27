(* BSIM7_3061.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3061) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45516806937797 ops=36624060 p=12 *)
Lemma bsim_3061_00 : halts (TM_from_str "1RB1LF_1RC1LG_1RD0LD_1LE0RB_---1RA_0LF0LA_0RE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36624076). vm_cast_no_check (eq_refl (Some true)). Qed.
