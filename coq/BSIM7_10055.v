(* BSIM7_10055.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10055) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23030309243702 ops=20625768 p=12 *)
Lemma bsim_10055_00 : halts (TM_from_str "1RB---_0RC0RE_1LD0RG_1LE0LD_1RC0LF_0RG0LD_1LA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20625784). vm_cast_no_check (eq_refl (Some true)). Qed.
