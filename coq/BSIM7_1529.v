(* BSIM7_1529.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1529) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22426554438961 ops=20703074 p=12 *)
Lemma bsim_1529_00 : halts (TM_from_str "1RB1RG_0RC0RF_0RD1LF_1LE0LE_0LA0LD_0RA---_1LE1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20703090). vm_cast_no_check (eq_refl (Some true)). Qed.
