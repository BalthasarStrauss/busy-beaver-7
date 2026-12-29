(* BSIM7_065.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 65) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=209146264241497177 ops=1965628410 p=12 *)
Lemma bsim_065_00 : halts (TM_from_str "1RB0LE_1LC1RF_0RD0LC_0LB0LE_1RD1RG_0RA0RE_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1965628426). vm_cast_no_check (eq_refl (Some true)). Qed.
