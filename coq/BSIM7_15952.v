(* BSIM7_15952.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15952) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53431678172782 ops=20274717 p=12 *)
Lemma bsim_15952_00 : halts (TM_from_str "1RB0RG_1RC1RF_1RD0LC_1LE0RE_1LA1LC_1LA1RC_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20274733). vm_cast_no_check (eq_refl (Some true)). Qed.
