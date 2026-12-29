(* BSIM7_1757.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1757) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1746777237949 ops=4726421 p=12 *)
Lemma bsim_1757_00 : halts (TM_from_str "1RB1LE_0RC1RD_1LA0RG_1RC0LF_1RG1LD_0LA0LF_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 4726437). vm_cast_no_check (eq_refl (Some true)). Qed.
