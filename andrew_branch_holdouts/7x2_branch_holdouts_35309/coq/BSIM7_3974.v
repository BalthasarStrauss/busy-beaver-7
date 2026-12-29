(* BSIM7_3974.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3974) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22845590882088 ops=36284155 p=9 *)
Lemma bsim_3974_00 : halts (TM_from_str "1RB0RA_0RC1RA_1RD1RE_1LE1RF_1LA0LD_0LE1RG_1RF---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 36284171). vm_cast_no_check (eq_refl (Some true)). Qed.
