(* BSIM7_16085.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16085) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=291648008904 ops=20076601 p=11 *)
Lemma bsim_16085_00 : halts (TM_from_str "1RB0LC_1LA0RE_0LD0RA_1RA0LF_1RG1LD_1LG---_1LB0LB") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 20076617). vm_cast_no_check (eq_refl (Some true)). Qed.
