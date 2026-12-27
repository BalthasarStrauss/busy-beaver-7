(* BSIM7_4982.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4982) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11658074402632 ops=21458994 p=12 *)
Lemma bsim_4982_00 : halts (TM_from_str "1RB1RF_0RC0RD_1RD1LD_1RE1LA_1LC0LE_---0RG_0RC1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21459010). vm_cast_no_check (eq_refl (Some true)). Qed.
