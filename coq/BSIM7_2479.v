(* BSIM7_2479.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2479) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20939252655 ops=34189844 p=6 *)
Lemma bsim_2479_00 : halts (TM_from_str "1RB1LF_0RC0RA_1LD0RE_1RC---_1LE1RB_0LG1LA_1LD0LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 34189860). vm_cast_no_check (eq_refl (Some true)). Qed.
