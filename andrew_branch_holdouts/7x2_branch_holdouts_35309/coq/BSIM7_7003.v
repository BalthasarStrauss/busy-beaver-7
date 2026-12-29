(* BSIM7_7003.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7003) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1190735213370 ops=233819867 p=6 *)
Lemma bsim_7003_00 : halts (TM_from_str "1RB---_0LC0RB_0RA1LD_0LE0LA_1LF0LG_1RB1LE_1LE1LB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 233819883). vm_cast_no_check (eq_refl (Some true)). Qed.
