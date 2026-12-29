(* BSIM7_4142.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4142) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119570604705270 ops=45274043 p=12 *)
Lemma bsim_4142_00 : halts (TM_from_str "1RB0LF_1RC1RF_1LD0LE_---1LC_1LA0LC_0RG0RE_1RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45274059). vm_cast_no_check (eq_refl (Some true)). Qed.
