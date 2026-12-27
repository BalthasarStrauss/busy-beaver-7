(* BSIM7_4821.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4821) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82347334390711 ops=29328272 p=10 *)
Lemma bsim_4821_00 : halts (TM_from_str "1RB0RG_1LC0LF_1RG1RD_1LE0RD_1LB---_0LD0LA_1LE1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 29328288). vm_cast_no_check (eq_refl (Some true)). Qed.
