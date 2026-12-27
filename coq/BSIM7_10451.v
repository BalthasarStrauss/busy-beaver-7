(* BSIM7_10451.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10451) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70216399897112 ops=44567854 p=12 *)
Lemma bsim_10451_00 : halts (TM_from_str "1RB0RF_0RC0LF_1LD1RG_0LE0LD_1RF1LD_1RA1RF_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44567870). vm_cast_no_check (eq_refl (Some true)). Qed.
