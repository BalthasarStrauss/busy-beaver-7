(* BSIM7_15870.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15870) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41311502973 ops=22970417 p=12 *)
Lemma bsim_15870_00 : halts (TM_from_str "1RB0RE_1LC1RF_---1LD_0LE0LA_1RA1LG_1RG0RD_0RC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22970433). vm_cast_no_check (eq_refl (Some true)). Qed.
