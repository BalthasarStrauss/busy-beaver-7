(* BSIM7_5033.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5033) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48785564836305 ops=29351968 p=12 *)
Lemma bsim_5033_00 : halts (TM_from_str "1RB1RF_1LC1LE_1RE1LD_1LA0LC_1RG0RA_---0RD_0RB1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29351984). vm_cast_no_check (eq_refl (Some true)). Qed.
