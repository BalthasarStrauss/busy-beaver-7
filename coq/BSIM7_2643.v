(* BSIM7_2643.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2643) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57281470823819 ops=34640316 p=12 *)
Lemma bsim_2643_00 : halts (TM_from_str "1RB1LC_1RC1RD_1LA0LD_1RC0RE_1RF0RA_---1RG_1RD0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34640332). vm_cast_no_check (eq_refl (Some true)). Qed.
