(* BSIM7_7511.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7511) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1852583008992031 ops=365993508 p=9 *)
Lemma bsim_7511_00 : halts (TM_from_str "1RB---_1LC0LB_0LD1LB_1LE1LA_1RF0RE_0RG0RE_0LA0RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 365993524). vm_cast_no_check (eq_refl (Some true)). Qed.
