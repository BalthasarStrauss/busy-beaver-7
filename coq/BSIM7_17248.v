(* BSIM7_17248.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17248) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82405733052524 ops=23308640 p=12 *)
Lemma bsim_17248_00 : halts (TM_from_str "1RB1LC_1LA1RA_1RD0RF_1RA1RE_0LG0RC_---0RA_0LD1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23308656). vm_cast_no_check (eq_refl (Some true)). Qed.
