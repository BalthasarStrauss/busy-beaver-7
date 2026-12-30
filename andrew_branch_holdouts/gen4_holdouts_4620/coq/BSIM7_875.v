(* BSIM7_875.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 875) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140840473994 ops=2143544074 p=12 *)
Lemma bsim_875_00 : halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0LG0LE_1RF0LA_1RC---_1RE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2143544090). vm_cast_no_check (eq_refl (Some true)). Qed.
