(* BSIM7_10870.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10870) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2921880150767 ops=45712999 p=6 *)
Lemma bsim_10870_00 : halts (TM_from_str "1RB1RA_0RC0RF_1LD1RG_1LE1LF_0RA1LD_0RE0LD_0RA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 45713015). vm_cast_no_check (eq_refl (Some true)). Qed.
