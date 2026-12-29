(* BSIM7_14198.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14198) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86950367219 ops=24450061 p=12 *)
Lemma bsim_14198_00 : halts (TM_from_str "1RB0LD_1RC0LG_0LA1RD_1RF0RE_1LC1RC_1LB1LF_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24450077). vm_cast_no_check (eq_refl (Some true)). Qed.
