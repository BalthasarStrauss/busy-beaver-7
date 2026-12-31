(* BSIM7_16339.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16339) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78743687159606 ops=21418897 p=7 *)
Lemma bsim_16339_00 : halts (TM_from_str "1RB0LG_1LC0RE_1RB0LD_1LA1RG_0RF---_0RC1RF_0LA0LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21418913). vm_cast_no_check (eq_refl (Some true)). Qed.
