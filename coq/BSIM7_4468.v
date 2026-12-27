(* BSIM7_4468.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4468) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=202941623368982 ops=30688167 p=12 *)
Lemma bsim_4468_00 : halts (TM_from_str "1RB0LD_1RC0RB_1LA1LC_1LG1LE_1RF---_0RC0LC_1LF1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30688183). vm_cast_no_check (eq_refl (Some true)). Qed.
