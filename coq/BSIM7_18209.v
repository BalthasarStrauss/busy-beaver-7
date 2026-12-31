(* BSIM7_18209.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18209) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18976101618 ops=22127313 p=6 *)
Lemma bsim_18209_00 : halts (TM_from_str "1RB1RF_1LC0RE_0LD0LC_1RE0LG_1RF---_0RG0RC_1RA1RF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 22127329). vm_cast_no_check (eq_refl (Some true)). Qed.
