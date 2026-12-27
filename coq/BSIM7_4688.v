(* BSIM7_4688.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4688) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=481694705724054 ops=28974768 p=8 *)
Lemma bsim_4688_00 : halts (TM_from_str "1RB1LD_1RC0RE_1LA0LC_0LA0LC_0RF---_1RG0LE_0RD1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28974784). vm_cast_no_check (eq_refl (Some true)). Qed.
