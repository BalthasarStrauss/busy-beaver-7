(* BSIM7_7328.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7328) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36953037903204 ops=20356456 p=12 *)
Lemma bsim_7328_00 : halts (TM_from_str "1RB0LD_0LB1LC_1RA0RE_1RF1RC_1LG1RD_1RE0LF_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20356472). vm_cast_no_check (eq_refl (Some true)). Qed.
