(* BSIM7_1614.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1614) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=755549161175 ops=3621641 p=10 *)
Lemma bsim_1614_00 : halts (TM_from_str "1RB1RG_0RC0LD_1LD1RC_1LE0RF_---1LF_1RA0LF_1RE1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 3621657). vm_cast_no_check (eq_refl (Some true)). Qed.
