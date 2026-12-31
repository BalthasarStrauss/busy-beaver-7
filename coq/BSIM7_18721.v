(* BSIM7_18721.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18721) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78311825874102 ops=24448133 p=10 *)
Lemma bsim_18721_00 : halts (TM_from_str "1RB0LA_0RC1RF_1RD0RE_1LE0RG_1LA0LE_1RB0LD_0LE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24448149). vm_cast_no_check (eq_refl (Some true)). Qed.
