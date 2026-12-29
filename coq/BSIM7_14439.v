(* BSIM7_14439.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14439) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108122170686 ops=22476179 p=12 *)
Lemma bsim_14439_00 : halts (TM_from_str "1RB1LF_1LC1RF_0LE0RD_---0RE_1LA0LG_0RB1RG_0LD0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22476195). vm_cast_no_check (eq_refl (Some true)). Qed.
