(* BSIM7_10795.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10795) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=138171550037828 ops=45307671 p=12 *)
Lemma bsim_10795_00 : halts (TM_from_str "1RB---_1LC0LF_1LD0LB_1RE0LC_0LE0RF_1RB1RG_0RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45307687). vm_cast_no_check (eq_refl (Some true)). Qed.
