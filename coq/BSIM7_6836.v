(* BSIM7_6836.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6836) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=110825733884666 ops=25315017 p=12 *)
Lemma bsim_6836_00 : halts (TM_from_str "1RB0RA_1LC1LB_1RA0LD_1LE0LE_1RB1RF_---0LG_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25315033). vm_cast_no_check (eq_refl (Some true)). Qed.
