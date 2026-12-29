(* BSIM7_13734.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13734) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=246861815492 ops=21270247 p=12 *)
Lemma bsim_13734_00 : halts (TM_from_str "1RB1LD_1RC1RF_0LA0RB_1LE0LE_1RC0LD_1RG---_0RC1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21270263). vm_cast_no_check (eq_refl (Some true)). Qed.
