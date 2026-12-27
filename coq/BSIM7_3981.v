(* BSIM7_3981.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3981) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=122444121015 ops=31373278 p=8 *)
Lemma bsim_3981_00 : halts (TM_from_str "1RB0LD_0LB1RC_1LA0RE_0LE1LC_1LF0RG_0LG---_1LA1LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31373294). vm_cast_no_check (eq_refl (Some true)). Qed.
