(* BSIM7_2080.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2080) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21709715224 ops=8439516 p=12 *)
Lemma bsim_2080_00 : halts (TM_from_str "1RB0RF_0LC1RE_0LG1LD_0LE0LC_1RA0LA_0RE---_1LD1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 8439532). vm_cast_no_check (eq_refl (Some true)). Qed.
