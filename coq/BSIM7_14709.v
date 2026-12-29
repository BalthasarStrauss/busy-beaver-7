(* BSIM7_14709.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14709) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59005106721604 ops=25463807 p=10 *)
Lemma bsim_14709_00 : halts (TM_from_str "1RB0RE_1LC0RD_1LF0LD_1RE1LF_1RC0RG_1RA0LF_1RC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25463823). vm_cast_no_check (eq_refl (Some true)). Qed.
