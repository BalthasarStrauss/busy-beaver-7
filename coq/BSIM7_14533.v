(* BSIM7_14533.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14533) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=184905746025 ops=24882514 p=10 *)
Lemma bsim_14533_00 : halts (TM_from_str "1RB1LF_1LC0RE_1RC0LD_1LA1LD_1RA0LF_0RG0LC_1LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24882530). vm_cast_no_check (eq_refl (Some true)). Qed.
