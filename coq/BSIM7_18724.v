(* BSIM7_18724.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18724) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28461913011779 ops=24467289 p=12 *)
Lemma bsim_18724_00 : halts (TM_from_str "1RB0RE_1LC1RF_1RA0LD_1LC0LD_0LF1RG_0RA0LE_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24467305). vm_cast_no_check (eq_refl (Some true)). Qed.
