(* BSIM7_3597.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3597) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=146290713966872 ops=38342624 p=12 *)
Lemma bsim_3597_00 : halts (TM_from_str "1RB1LE_1RC1LG_0RD0RE_1LE1RF_0LA0LE_1RB---_0RG0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38342640). vm_cast_no_check (eq_refl (Some true)). Qed.
