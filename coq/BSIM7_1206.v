(* BSIM7_1206.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1206) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12226921096027 ops=21313875 p=12 *)
Lemma bsim_1206_00 : halts (TM_from_str "1RB1RE_1LC0RF_0LF0LD_0LE1LC_1RA0RA_1LG1LD_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21313891). vm_cast_no_check (eq_refl (Some true)). Qed.
