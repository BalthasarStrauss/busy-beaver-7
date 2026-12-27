(* BSIM7_3310.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3310) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108362389156667 ops=38010816 p=12 *)
Lemma bsim_3310_00 : halts (TM_from_str "1RB0LF_1LC1RG_1LD1LC_0RE0LD_0RA1RA_1LB1RD_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38010832). vm_cast_no_check (eq_refl (Some true)). Qed.
