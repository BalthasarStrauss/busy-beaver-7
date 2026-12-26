(* BSIM7_1511.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1511) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38356001122315 ops=24459531 p=8 *)
Lemma bsim_1511_00 : halts (TM_from_str "1RB0LE_1LC1RF_1RD1LC_0RA0RE_1LA0LE_0RC1RG_1LA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24459547). vm_cast_no_check (eq_refl (Some true)). Qed.
