(* BSIM7_2139.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2139) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74583137150241 ops=30306849 p=12 *)
Lemma bsim_2139_00 : halts (TM_from_str "1RB1LD_1LC0LE_1RA1LC_---1RB_0LA1LF_1RG1LB_0RE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30306865). vm_cast_no_check (eq_refl (Some true)). Qed.
