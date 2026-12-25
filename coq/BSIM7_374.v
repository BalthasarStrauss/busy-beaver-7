(* BSIM7_374.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 374) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18326091008 ops=94972456 p=12 *)
Lemma bsim_374_00 : halts (TM_from_str "1RB0LG_0LC0RE_0LD1LC_1LA1LE_1RF0RA_1LF1RE_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 94972472). vm_cast_no_check (eq_refl (Some true)). Qed.
