(* BSIM7_10838.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10838) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82096889183870 ops=45553038 p=12 *)
Lemma bsim_10838_00 : halts (TM_from_str "1RB1LA_1RC1LC_1RD0LE_0LA0RB_0LA1LF_0LG0LC_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45553054). vm_cast_no_check (eq_refl (Some true)). Qed.
