(* BSIM7_1302.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1302) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=163215334453718 ops=21397124 p=8 *)
Lemma bsim_1302_00 : halts (TM_from_str "1RB1RE_1LC1RD_0LA0RB_0RB1RG_1LF1RF_---0LC_1RA0LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21397140). vm_cast_no_check (eq_refl (Some true)). Qed.
