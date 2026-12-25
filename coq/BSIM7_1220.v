(* BSIM7_1220.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1220) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79465815613602 ops=20510191 p=12 *)
Lemma bsim_1220_00 : halts (TM_from_str "1RB0RD_1LC0RE_1LD0LB_1RC1RF_1LF---_1LG1RA_1RD0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20510207). vm_cast_no_check (eq_refl (Some true)). Qed.
