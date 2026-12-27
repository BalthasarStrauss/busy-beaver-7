(* BSIM7_4589.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4589) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135009117040 ops=29850382 p=12 *)
Lemma bsim_4589_00 : halts (TM_from_str "1RB1LE_0RC1RB_0LD1RF_1LA0LG_1LD0LB_---1RE_1LE1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29850398). vm_cast_no_check (eq_refl (Some true)). Qed.
