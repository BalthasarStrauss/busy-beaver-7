(* BSIM7_4236.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4236) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19147100400823 ops=30858513 p=8 *)
Lemma bsim_4236_00 : halts (TM_from_str "1RB0LD_1RC0LF_0LA1RE_1LA0RE_1RD0RA_1LC0LG_0RF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30858529). vm_cast_no_check (eq_refl (Some true)). Qed.
