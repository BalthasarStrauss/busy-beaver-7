(* BSIM7_16776.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16776) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42668928038 ops=23029703 p=12 *)
Lemma bsim_16776_00 : halts (TM_from_str "1RB1RF_1LC0RA_1RA1LD_0RE0LC_1LE1LF_1RG1LF_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23029719). vm_cast_no_check (eq_refl (Some true)). Qed.
