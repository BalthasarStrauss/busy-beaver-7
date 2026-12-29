(* BSIM7_1259.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1259) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=294129858404 ops=2330394 p=12 *)
Lemma bsim_1259_00 : halts (TM_from_str "1RB0LF_1LC1RE_0RD0LC_0LB1LE_0RA0RF_1RD1RG_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2330410). vm_cast_no_check (eq_refl (Some true)). Qed.
