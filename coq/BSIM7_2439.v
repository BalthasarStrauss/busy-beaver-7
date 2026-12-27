(* BSIM7_2439.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2439) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56720572066184 ops=33692292 p=12 *)
Lemma bsim_2439_00 : halts (TM_from_str "1RB1LF_1RC---_1LD1RG_0RE1RD_1LF1RC_0LA0LF_1LA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33692308). vm_cast_no_check (eq_refl (Some true)). Qed.
