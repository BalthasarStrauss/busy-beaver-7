(* BSIM7_5011.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5011) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34245871669261 ops=26364934 p=10 *)
Lemma bsim_5011_00 : halts (TM_from_str "1RB1LD_0LC1RE_---0RD_1LE1LA_1LF0RE_0LG0LA_1RA0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26364950). vm_cast_no_check (eq_refl (Some true)). Qed.
