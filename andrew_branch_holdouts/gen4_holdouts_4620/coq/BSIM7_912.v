(* BSIM7_912.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 912) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140840475168 ops=2143544094 p=12 *)
Lemma bsim_912_00 : halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC0RE_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2143544110). vm_cast_no_check (eq_refl (Some true)). Qed.
