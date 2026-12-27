(* BSIM7_2119.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2119) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104292245506203 ops=30038980 p=12 *)
Lemma bsim_2119_00 : halts (TM_from_str "1RB0LE_1LC0RE_1RE0LD_0LB1LG_1RA0RF_0RA---_0LA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30038996). vm_cast_no_check (eq_refl (Some true)). Qed.
