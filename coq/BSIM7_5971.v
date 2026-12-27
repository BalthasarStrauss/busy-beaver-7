(* BSIM7_5971.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5971) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1868359643632 ops=29153522 p=12 *)
Lemma bsim_5971_00 : halts (TM_from_str "1RB0LD_1RC0RD_1LA1LC_0LF0RE_1RF1RD_0LG1RE_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29153538). vm_cast_no_check (eq_refl (Some true)). Qed.
