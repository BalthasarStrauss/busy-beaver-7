(* BSIM7_3625.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3625) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91206643217 ops=39841804 p=12 *)
Lemma bsim_3625_00 : halts (TM_from_str "1RB1LA_0LC1RF_---1LD_0RD1LE_1RA0LC_1RE1RG_0RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39841820). vm_cast_no_check (eq_refl (Some true)). Qed.
