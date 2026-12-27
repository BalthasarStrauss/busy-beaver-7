(* BSIM7_2714.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2714) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=216052674952697 ops=26290877 p=10 *)
Lemma bsim_2714_00 : halts (TM_from_str "1RB---_1RC0RB_1LD0LE_1RG1LC_1LF0RE_1RB1LA_0LF0LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26290893). vm_cast_no_check (eq_refl (Some true)). Qed.
