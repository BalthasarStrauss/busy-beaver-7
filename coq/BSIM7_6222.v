(* BSIM7_6222.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6222) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=144753647261367 ops=37822746 p=12 *)
Lemma bsim_6222_00 : halts (TM_from_str "1RB0RC_1RC0LD_1LD0RF_1LE1RA_1RD0LC_1RG1RA_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37822762). vm_cast_no_check (eq_refl (Some true)). Qed.
