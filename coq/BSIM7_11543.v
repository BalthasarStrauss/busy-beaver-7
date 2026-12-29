(* BSIM7_11543.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11543) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67334096271546 ops=28690503 p=9 *)
Lemma bsim_11543_00 : halts (TM_from_str "1RB1RA_0RC1RE_1RD0RF_1LE1LG_0LA0LD_1RB---_0RE0LG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 28690519). vm_cast_no_check (eq_refl (Some true)). Qed.
